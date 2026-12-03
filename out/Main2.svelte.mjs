import 'svelte/internal/init-operations';
import 'svelte/internal/disclose-version';
import * as $ from '/Users/baseballyama/git/svelte.spec/node_modules/.pnpm/svelte@5.59.2/node_modules/svelte/src/internal/client/index.js';

var root = $.from_html(`<div><!></div>`);

export default function Main2($$anchor) {
	let tag = 'svg';
	var div = root();
	var node = $.child(div);

	$.element(node, () => tag, false);
	$.reset(div);
	$.append($$anchor, div);
}