<script>
	import { install, call, run } from './mock.js';

	install();
	export const c = $state({ scene: -1 });
	export const values = $state([{ open: true }, { open: undefined }, { open: "x" }]);
	export const play = run;
</script>

{#if c.scene === 0}
	<details
		data-scene="0"
		bind:open={() => values[0].open, (v) => { call('open', v, values[0].open); values[0].open = v; }}
	><summary>s</summary></details>
{:else if c.scene === 1}
	<details
		data-scene="1"
		bind:open={values[1].open}
	><summary>s</summary></details>
{:else if c.scene === 2}
	<details
		data-scene="2"
		bind:open={() => values[2].open, (v) => { call('open', v, values[2].open); }}
	><summary>s</summary></details>
{/if}
