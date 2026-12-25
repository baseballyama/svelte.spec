<script>
	import { events, fn } from './page.js';

	export const page = events;

	let objects = $state.raw({
		b: {
			onauxclick: fn('b onauxclick'),
			onblur: fn('b onblur'),
			onfocus: fn('b onfocus'),
			onmouseenter: fn('b onmouseenter'),
			onmouseleave: fn('b onmouseleave'),
			onpointerenter: fn('b onpointerenter'),
			onpointerleave: fn('b onpointerleave'),
			onpointercancel: fn('b onpointercancel'),
			ontouchcancel: fn('b ontouchcancel'),
			onwheel: fn('b onwheel'),
			onscroll: fn('b onscroll'),
			onsubmit: fn('b onsubmit'),
			onreset: fn('b onreset'),
			oninvalid: fn('b oninvalid'),
			onselect: fn('b onselect'),
			onkeypress: fn('b onkeypress'),
			onload: fn('b onload'),
			onplay: fn('b onplay'),
			ontransitionend: fn('b ontransitionend'),
			onanimationend: fn('b onanimationend'),
			ontoggle: fn('b ontoggle'),
			oncancel: fn('b oncancel'),
			onclose: fn('b onclose'),
			oncopy: fn('b oncopy'),
			onpaste: fn('b onpaste'),
			ondrag: fn('b ondrag'),
			ondrop: fn('b ondrop'),
			onmyevent: fn('b onmyevent')
		}
	});
</script>

<div data-n="a">
	<div data-n="b" {...objects.b}>b</div>
</div>
