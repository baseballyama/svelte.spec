<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		b: {
			onbeforeinputcapture: fn('b onbeforeinputcapture'),
			onclickcapture: fn('b onclickcapture'),
			onchangecapture: fn('b onchangecapture'),
			ondblclickcapture: fn('b ondblclickcapture'),
			oncontextmenucapture: fn('b oncontextmenucapture'),
			onfocusincapture: fn('b onfocusincapture'),
			onfocusoutcapture: fn('b onfocusoutcapture'),
			oninputcapture: fn('b oninputcapture'),
			onkeydowncapture: fn('b onkeydowncapture'),
			onkeyupcapture: fn('b onkeyupcapture'),
			onmousedowncapture: fn('b onmousedowncapture'),
			onmousemovecapture: fn('b onmousemovecapture'),
			onmouseoutcapture: fn('b onmouseoutcapture'),
			onmouseovercapture: fn('b onmouseovercapture'),
			onmouseupcapture: fn('b onmouseupcapture'),
			onpointerdowncapture: fn('b onpointerdowncapture'),
			onpointermovecapture: fn('b onpointermovecapture'),
			onpointeroutcapture: fn('b onpointeroutcapture'),
			onpointerovercapture: fn('b onpointerovercapture'),
			onpointerupcapture: fn('b onpointerupcapture'),
			ontouchendcapture: fn('b ontouchendcapture'),
			ontouchmovecapture: fn('b ontouchmovecapture'),
			ontouchstartcapture: fn('b ontouchstartcapture')
		}
	});
</script>

<div data-n="a" onclickcapture={() => log('a onclickcapture')} oninputcapture={() => log('a oninputcapture')}>
	<div data-n="b" {...objects.b}>b</div>
</div>
