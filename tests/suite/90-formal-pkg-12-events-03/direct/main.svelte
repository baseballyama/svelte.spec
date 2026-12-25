<script>
	import { events, log } from './page.js';

	export const page = events;
</script>

<div data-n="a">
	<div data-n="b" onauxclick={() => log('b onauxclick')} onblur={() => log('b onblur')} onfocus={() => log('b onfocus')} onmouseenter={() => log('b onmouseenter')} onmouseleave={() => log('b onmouseleave')} onpointerenter={() => log('b onpointerenter')} onpointerleave={() => log('b onpointerleave')} onpointercancel={() => log('b onpointercancel')} ontouchcancel={() => log('b ontouchcancel')} onwheel={() => log('b onwheel')} onscroll={() => log('b onscroll')} onsubmit={() => log('b onsubmit')} onreset={() => log('b onreset')} oninvalid={() => log('b oninvalid')} onselect={() => log('b onselect')} onkeypress={() => log('b onkeypress')} onload={() => log('b onload')} onplay={() => log('b onplay')} ontransitionend={() => log('b ontransitionend')} onanimationend={() => log('b onanimationend')} ontoggle={() => log('b ontoggle')} oncancel={() => log('b oncancel')} onclose={() => log('b onclose')} oncopy={() => log('b oncopy')} onpaste={() => log('b onpaste')} ondrag={() => log('b ondrag')} ondrop={() => log('b ondrop')} onmyevent={() => log('b onmyevent')}>b</div>
</div>
