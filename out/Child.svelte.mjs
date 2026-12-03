import 'svelte/internal/init-operations';
import 'svelte/internal/disclose-version';
import * as $ from '/Users/baseballyama/git/svelte.spec/node_modules/.pnpm/svelte@5.59.2/node_modules/svelte/src/internal/client/index.js';

var root = $.from_html(`<span> </span>`);

export default function Child($$anchor, $$props) {
	let y = $.prop($$props, 'y', 3, 'dflt');
	var span = root();
	var text = $.only_child(span, true);

	$.template_effect(() => $.set_text(text, y()));
	$.append($$anchor, span);
}