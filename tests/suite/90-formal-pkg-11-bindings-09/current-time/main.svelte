<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ currentTime: undefined }, { currentTime: 5 }, { currentTime: "abc" }, { currentTime: 2 }, { currentTime: 1 }, { currentTime: 1 }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<video
		data-scene="0"
		bind:currentTime={() => values[0].currentTime, (v) => { call('currentTime', v, values[0].currentTime); values[0].currentTime = v; }}
	></video>
{:else if c.scene === 1}
	<audio
		data-scene="1"
		bind:currentTime={() => values[1].currentTime, (v) => { call('currentTime', v, values[1].currentTime); values[1].currentTime = v; }}
	></audio>
{:else if c.scene === 2}
	<audio
		data-scene="2"
		bind:currentTime={values[2].currentTime}
	></audio>
{:else if c.scene === 3}
	<audio
		data-scene="3"
		bind:currentTime={() => values[3].currentTime, (v) => { call('currentTime', v, values[3].currentTime); }}
	></audio>
{:else if c.scene === 4}
	<audio
		data-scene="4"
		bind:currentTime={() => values[4].currentTime, (v) => { call('currentTime', v, values[4].currentTime); values[4].currentTime = v; }}
	></audio>
{:else if c.scene === 5}
	<audio
		data-scene="5"
		bind:currentTime={() => values[5].currentTime, (v) => { call('currentTime', v, values[5].currentTime); values[5].currentTime = v; }}
	></audio>
{/if}
