<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ clientWidth: "initial", clientHeight: "initial", offsetWidth: "initial", offsetHeight: "initial" }, { clientWidth: "initial", clientHeight: "initial", offsetWidth: "initial", offsetHeight: "initial" }, { offsetWidth: "initial" }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<div
		data-scene="0"
		bind:clientWidth={null, (v) => { call('clientWidth', v, values[0].clientWidth); values[0].clientWidth = v; }}
		bind:clientHeight={null, (v) => { call('clientHeight', v, values[0].clientHeight); values[0].clientHeight = v; }}
		bind:offsetWidth={null, (v) => { call('offsetWidth', v, values[0].offsetWidth); values[0].offsetWidth = v; }}
		bind:offsetHeight={null, (v) => { call('offsetHeight', v, values[0].offsetHeight); values[0].offsetHeight = v; }}
	></div>
{:else if c.scene === 1}
	<div
		data-scene="1"
		bind:clientWidth={values[1].clientWidth}
		bind:clientHeight={values[1].clientHeight}
		bind:offsetWidth={values[1].offsetWidth}
		bind:offsetHeight={values[1].offsetHeight}
	></div>
{:else if c.scene === 2}
	<p
		data-scene="2"
		bind:offsetWidth={null, (v) => { call('offsetWidth', v, values[2].offsetWidth); values[2].offsetWidth = v; }}
	></p>
{/if}
