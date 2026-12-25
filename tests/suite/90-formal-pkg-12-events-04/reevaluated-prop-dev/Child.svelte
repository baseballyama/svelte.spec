<script>
	import { log } from './lib.js';

	let { s0, s1, s1: d0 = () => log('default', undefined) } = $props();
</script>

<div data-n="0" onclick={s0} onping={d0} onpingcapture={s0}></div>
<div data-n="1" onclick={s1 ? s0 : null} onping={s0}></div>
