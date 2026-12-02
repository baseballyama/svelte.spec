import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.mark","css.scope.own-elements"],
	description: "Elements whose class value is undefined, null, false or empty bear the scope (ported from the reference test css/undefined-with-scope)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		for (const p of target.querySelectorAll('p')) assert.equal(window.getComputedStyle(p).color, 'rgb(255, 0, 0)', p.textContent);
	}
});
