<script>
	import { events, log } from './page.js';

	export const page = events;
</script>

<div data-n="a">
	<div data-n="b" onbeforeinput={() => log('b onbeforeinput')} onclick={() => log('b onclick')} onchange={() => log('b onchange')} ondblclick={() => log('b ondblclick')} oncontextmenu={() => log('b oncontextmenu')} onfocusin={() => log('b onfocusin')} onfocusout={() => log('b onfocusout')} oninput={() => log('b oninput')} onkeydown={() => log('b onkeydown')} onkeyup={() => log('b onkeyup')} onmousedown={() => log('b onmousedown')} onmousemove={() => log('b onmousemove')} onmouseout={() => log('b onmouseout')} onmouseover={() => log('b onmouseover')} onmouseup={() => log('b onmouseup')} onpointerdown={() => log('b onpointerdown')} onpointermove={() => log('b onpointermove')} onpointerout={() => log('b onpointerout')} onpointerover={() => log('b onpointerover')} onpointerup={() => log('b onpointerup')} ontouchend={() => log('b ontouchend')} ontouchmove={() => log('b ontouchmove')} ontouchstart={() => log('b ontouchstart')}>b</div>
</div>
