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
			['not monochrome', 'not monochrome'],
			['color and monochrome', 'color and monochrome'],
			['color or monochrome', 'color or monochrome'],
			['only', 'only'],
			['notprint', '(notprint)'],
			['color, not', 'color, not'],
			['only screen', 'only screen'],
			['random,screen', 'random,screen'],
			['prefers-color-scheme: dark', '(prefers-color-scheme: dark)'],
			['Screen', '(Screen)'],
			['screens', '(screens)'],
			['()', '(())'],
			['(\n)', '((\n))'],
			['(max-width: 599px), (min-width: 900px)', '(max-width: 599px), (min-width: 900px)'],
			['screen,print', 'screen,print'],
			['screen,      print', 'screen,      print'],
			['screen,      random', 'screen,      random']
		];
		for (const [input, expected] of cases) {
			new m.MediaQuery(input);
			assert.equal(window.__specMedia.lists.at(-1).media, expected, input);
		}
	}
});
