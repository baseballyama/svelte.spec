<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ contentRect: "initial", contentBoxSize: "initial", borderBoxSize: "initial", devicePixelContentBoxSize: "initial" }, { contentRect: "initial", contentBoxSize: "initial", borderBoxSize: "initial", devicePixelContentBoxSize: "initial" }, { contentRect: "initial" }, { contentBoxSize: "initial" }, { borderBoxSize: "initial" }, { devicePixelContentBoxSize: "initial" }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<div
		data-scene="0"
		bind:contentRect={null, (v) => { call('contentRect', v, values[0].contentRect); values[0].contentRect = v; }}
		bind:contentBoxSize={null, (v) => { call('contentBoxSize', v, values[0].contentBoxSize); values[0].contentBoxSize = v; }}
		bind:borderBoxSize={null, (v) => { call('borderBoxSize', v, values[0].borderBoxSize); values[0].borderBoxSize = v; }}
		bind:devicePixelContentBoxSize={null, (v) => { call('devicePixelContentBoxSize', v, values[0].devicePixelContentBoxSize); values[0].devicePixelContentBoxSize = v; }}
	></div>
{:else if c.scene === 1}
	<div
		data-scene="1"
		bind:contentRect={values[1].contentRect}
		bind:contentBoxSize={values[1].contentBoxSize}
		bind:borderBoxSize={values[1].borderBoxSize}
		bind:devicePixelContentBoxSize={values[1].devicePixelContentBoxSize}
	></div>
{:else if c.scene === 2}
	<p
		data-scene="2"
		bind:contentRect={null, (v) => { call('contentRect', v, values[2].contentRect); values[2].contentRect = v; }}
	></p>
{:else if c.scene === 3}
	<p
		data-scene="3"
		bind:contentBoxSize={null, (v) => { call('contentBoxSize', v, values[3].contentBoxSize); values[3].contentBoxSize = v; }}
	></p>
{:else if c.scene === 4}
	<p
		data-scene="4"
		bind:borderBoxSize={null, (v) => { call('borderBoxSize', v, values[4].borderBoxSize); values[4].borderBoxSize = v; }}
	></p>
{:else if c.scene === 5}
	<p
		data-scene="5"
		bind:devicePixelContentBoxSize={null, (v) => { call('devicePixelContentBoxSize', v, values[5].devicePixelContentBoxSize); values[5].devicePixelContentBoxSize = v; }}
	></p>
{/if}
