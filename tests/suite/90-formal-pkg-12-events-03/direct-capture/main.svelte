<script>
	import { events, log } from './page.js';

	export const page = events;
</script>

<div data-n="a" onclickcapture={() => log('a onclickcapture')} oninputcapture={() => log('a oninputcapture')}>
	<div data-n="b" onbeforeinputcapture={() => log('b onbeforeinputcapture')} onclickcapture={() => log('b onclickcapture')} onchangecapture={() => log('b onchangecapture')} ondblclickcapture={() => log('b ondblclickcapture')} oncontextmenucapture={() => log('b oncontextmenucapture')} onfocusincapture={() => log('b onfocusincapture')} onfocusoutcapture={() => log('b onfocusoutcapture')} oninputcapture={() => log('b oninputcapture')} onkeydowncapture={() => log('b onkeydowncapture')} onkeyupcapture={() => log('b onkeyupcapture')} onmousedowncapture={() => log('b onmousedowncapture')} onmousemovecapture={() => log('b onmousemovecapture')} onmouseoutcapture={() => log('b onmouseoutcapture')} onmouseovercapture={() => log('b onmouseovercapture')} onmouseupcapture={() => log('b onmouseupcapture')} onpointerdowncapture={() => log('b onpointerdowncapture')} onpointermovecapture={() => log('b onpointermovecapture')} onpointeroutcapture={() => log('b onpointeroutcapture')} onpointerovercapture={() => log('b onpointerovercapture')} onpointerupcapture={() => log('b onpointerupcapture')} ontouchendcapture={() => log('b ontouchendcapture')} ontouchmovecapture={() => log('b ontouchmovecapture')} ontouchstartcapture={() => log('b ontouchstartcapture')}>b</div>
</div>
