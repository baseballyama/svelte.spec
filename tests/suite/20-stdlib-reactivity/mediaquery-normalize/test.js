import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.mediaquery.normalize"],
	description: "The query passed to matchMedia is parenthesized unless it has a parenthesized part or a media type or logical keyword",
	kind: "runtime",

	test({ module: m, assert, window }) {
		const cases = [
			['max-width: 600px', '(max-width: 600px)'],
			['(min-width: 1px)', '(min-width: 1px)'],
			['screen and (min-width: 1px)', 'screen and (min-width: 1px)'],
			['screen', 'screen'],
			['print', 'print'],
			['all', 'all'],
			['not print', 'not print'],
			['only screen', 'only screen'],
			['random,screen', 'random,screen'],
			['prefers-color-scheme: dark', '(prefers-color-scheme: dark)'],
			['Screen', '(Screen)'],
			['screens', '(screens)'],
			['()', '(())'],
			['(\n)', '((\n))']
		];
		for (const [input, expected] of cases) {
			new m.MediaQuery(input);
			assert.equal(window.__specMedia.lists.at(-1).media, expected, input);
		}
	}
});
