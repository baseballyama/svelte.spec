<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ paused: false }, { paused: true }, { paused: false }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<audio
		data-scene="0"
		bind:paused={() => values[0].paused, (v) => { call('paused', v, values[0].paused); values[0].paused = v; }}
	></audio>
{:else if c.scene === 1}
	<audio
		data-scene="1"
		bind:paused={() => values[1].paused, (v) => { call('paused', v, values[1].paused); values[1].paused = v; }}
	></audio>
{:else if c.scene === 2}
	<audio
		data-scene="2"
		bind:paused={() => values[2].paused, (v) => { call('paused', v, values[2].paused); values[2].paused = v; }}
	></audio>
{/if}
