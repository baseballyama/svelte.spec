import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.transition'],
	description: 'When the key changes, the new content is inserted immediately while the old content plays its outro; the intro of the new content plays',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		raf.tick(200);
		const old = output.querySelector('p');

		button.click();
		flushSync();
		raf.tick(250);
		const ps = [...output.querySelectorAll('p')];
		assert.equal(ps.length, 2);
		assert.equal(ps[0], old);
		const fresh = ps.find((p) => p !== old);
		assert.equal(fresh.textContent, '2');
		assert.ok(Number(fresh.style.opacity) < 1);

		raf.tick(400);
		assert.htmlEqual(output.innerHTML, '<p>2</p>');
	}
});
