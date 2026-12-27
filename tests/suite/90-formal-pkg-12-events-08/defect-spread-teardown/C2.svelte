<script>
	import { h, s } from './page.svelte.js';
</script>

<div>
	<audio data-k="2" {...{ onplay: h(5), onwheel: s.v[1] ? h(6) : null }} {...s.v[1] ? { onping: h(7), onpingcapture: h(8) } : {}}></audio>
</div>
