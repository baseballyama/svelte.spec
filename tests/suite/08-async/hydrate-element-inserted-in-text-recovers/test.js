import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'api.hydrate.mismatch-async'],
	description: "When an element was inserted into the text of a branch of server output that is hydrated after an await, hydration recovers: the content is rendered as by mount (hydrate only: tests a crafted target)",
	kind: 'runtime',
	modes: ['hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, List } = instance.api;
		const settle = () => new Promise((fulfil) => setTimeout(fulfil, 5));
		const html = target.innerHTML;
		await settle();
		const container = document.createElement('div');
		container.innerHTML = html.replace('123', '<a href="tel:123">123</a>');
		document.body.appendChild(container);
		const rejections = [];
		const onrejection = (error) => rejections.push(error);
		process.on('unhandledRejection', onrejection);
		const exports = hydrate(List, { target: container });
		await settle();
		process.off('unhandledRejection', onrejection);
		assert.htmlEqual(container.innerHTML, '<ul><li>Call 123 today</li></ul>');
		assert.equal(rejections.length, 0);
		await unmount(exports);
		container.remove();
	}
});
