<script module>
	import './setup.js';
</script>

<script>
	let cw = $state('?');
	let ch = $state('?');
	let ow = $state('?');
	let oh = $state('?');
	let show = $state(true);
</script>

{#if show}
	<div bind:clientWidth={cw} bind:clientHeight={ch} bind:offsetWidth={ow} bind:offsetHeight={oh}></div>
{/if}
<button onclick={() => (show = false)}>hide</button>
<output>{cw} {ch} {ow} {oh}</output>
