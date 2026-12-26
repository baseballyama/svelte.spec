<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ playbackRate: 2 }, { playbackRate: undefined }, { playbackRate: "2" }, { playbackRate: 1 }, { playbackRate: 2 }, { playbackRate: 2 }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<video
		data-scene="0"
		bind:playbackRate={() => values[0].playbackRate, (v) => { call('playbackRate', v); values[0].playbackRate = v; }}
	></video>
{:else if c.scene === 1}
	<audio
		data-scene="1"
		bind:playbackRate={() => values[1].playbackRate, (v) => { call('playbackRate', v); values[1].playbackRate = v; }}
	></audio>
{:else if c.scene === 2}
	<audio
		data-scene="2"
		bind:playbackRate={values[2].playbackRate}
	></audio>
{:else if c.scene === 3}
	<audio
		data-scene="3"
		bind:playbackRate={() => values[3].playbackRate, (v) => { call('playbackRate', v); values[3].playbackRate = v; }}
	></audio>
{:else if c.scene === 4}
	<audio
		data-scene="4"
		bind:playbackRate={() => values[4].playbackRate, (v) => { call('playbackRate', v); values[4].playbackRate = 3; }}
	></audio>
{:else if c.scene === 5}
	<audio
		data-scene="5"
		bind:playbackRate={() => values[5].playbackRate, (v) => { call('playbackRate', v); }}
	></audio>
{/if}
