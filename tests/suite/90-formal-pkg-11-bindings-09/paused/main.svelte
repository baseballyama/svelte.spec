<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ paused: undefined }, { paused: null }, { paused: false }, { paused: true }, { paused: "" }, { paused: true }]);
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
		bind:paused={values[1].paused}
	></audio>
{:else if c.scene === 2}
	<video
		data-scene="2"
		bind:paused={() => values[2].paused, (v) => { call('paused', v, values[2].paused); values[2].paused = v; }}
	></video>
{:else if c.scene === 3}
	<video
		data-scene="3"
		bind:paused={() => values[3].paused, (v) => { call('paused', v, values[3].paused); values[3].paused = v; }}
	></video>
{:else if c.scene === 4}
	<video
		data-scene="4"
		bind:paused={() => values[4].paused, (v) => { call('paused', v, values[4].paused); values[4].paused = v; }}
	></video>
{:else if c.scene === 5}
	<video
		data-scene="5"
		bind:paused={() => values[5].paused, (v) => { call('paused', v, values[5].paused); }}
	></video>
{/if}
