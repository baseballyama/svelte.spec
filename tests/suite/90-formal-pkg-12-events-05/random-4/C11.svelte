<script>
	import { fires, h, run } from './page.svelte.js';
	import C12 from './C12.svelte';
</script>

<div data-k="35" onping={h(82)} onpointerenter={h(83)}>
	<div data-k="36" onpointerentercapture={h(79)} onclick={h(80)}>
		<div data-k="37" onpointerdown={h(78)}></div>
	</div>
	<div data-k="38" onpointerdowncapture={h(81)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
</div>
<C12 />
