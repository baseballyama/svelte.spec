import 'svelte/internal/init-operations';
import 'svelte/internal/disclose-version';
import * as $ from '/Users/baseballyama/git/svelte.spec/node_modules/.pnpm/svelte@5.59.2/node_modules/svelte/src/internal/client/index.js';
import Child from './Child.svelte.mjs';

var root = $.from_html(`<div><!></div>`);

export default function Main1($$anchor) {
	let o = $.proxy({ id: 1 });
	var div = root();
	var node = $.child(div);

	Child(node, {
		get y() {
			return o.missing;
		}
	});

	$.reset(div);
	$.append($$anchor, div);
}