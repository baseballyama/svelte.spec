<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ playbackRate: 2 }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<video
		data-scene="0"
		bind:playbackRate={() => values[0].playbackRate, (v) => { call('playbackRate', v, values[0].playbackRate); values[0].playbackRate = v; }}
	></video>
{/if}
