<script>
	import { events, fn } from './page.js';

	export const page = events;

	let objects = $state.raw({
		b: {
			onbeforeinput: fn('b onbeforeinput'),
			onclick: fn('b onclick'),
			onchange: fn('b onchange'),
			ondblclick: fn('b ondblclick'),
			oncontextmenu: fn('b oncontextmenu'),
			onfocusin: fn('b onfocusin'),
			onfocusout: fn('b onfocusout'),
			oninput: fn('b oninput'),
			onkeydown: fn('b onkeydown'),
			onkeyup: fn('b onkeyup'),
			onmousedown: fn('b onmousedown'),
			onmousemove: fn('b onmousemove'),
			onmouseout: fn('b onmouseout'),
			onmouseover: fn('b onmouseover'),
			onmouseup: fn('b onmouseup'),
			onpointerdown: fn('b onpointerdown'),
			onpointermove: fn('b onpointermove'),
			onpointerout: fn('b onpointerout'),
			onpointerover: fn('b onpointerover'),
			onpointerup: fn('b onpointerup'),
			ontouchend: fn('b ontouchend'),
			ontouchmove: fn('b ontouchmove'),
			ontouchstart: fn('b ontouchstart')
		}
	});
</script>

<div data-n="a">
	<div data-n="b" {...objects.b}>b</div>
</div>
