<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ buffered: undefined }, { buffered: undefined }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<audio
		data-scene="0"
		bind:buffered={null, (v) => { call('buffered', v, values[0].buffered); values[0].buffered = v; }}
	></audio>
{:else if c.scene === 1}
	<audio
		data-scene="1"
		bind:buffered={null, (v) => { call('buffered', v, values[1].buffered); }}
	></audio>
{/if}
