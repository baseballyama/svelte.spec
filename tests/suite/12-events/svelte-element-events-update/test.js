import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.svelte-element', 'event.spread.update'],
	description: 'When the tag of a svelte:element changes, the new element has the handlers; when the handler expression changes, the new value is called; when the element is removed, nothing is left',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync, window }) {
		const fire = () => {
			const el = target.querySelector('.el');
			el.click();
			el.dispatchEvent(new window.Event('ping'));
		};
		fire();
		target.querySelector('.tag').click();
		flushSync();
		assert.equal(target.querySelector('.el').nodeName, 'DIV');
		fire();
		target.querySelector('.handler').click();
		flushSync();
		fire();
		target.querySelector('.none').click();
		flushSync();
		assert.equal(target.querySelector('.el'), null);
		assert.deepEqual(logs, ['first', ['ping', 'button'], 'first', ['ping', 'div'], 'second', ['ping', 'div']]);
	}
});
