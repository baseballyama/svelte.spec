<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ indeterminate: true }, { indeterminate: undefined }, { indeterminate: "x" }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<input
		data-scene="0"
		type="checkbox"
		bind:indeterminate={() => values[0].indeterminate, (v) => { call('indeterminate', v, values[0].indeterminate); values[0].indeterminate = v; }}
	/>
{:else if c.scene === 1}
	<input
		data-scene="1"
		type="checkbox"
		bind:indeterminate={values[1].indeterminate}
	/>
{:else if c.scene === 2}
	<input
		data-scene="2"
		type="checkbox"
		bind:indeterminate={() => values[2].indeterminate, (v) => { call('indeterminate', v, values[2].indeterminate); }}
	/>
{/if}
