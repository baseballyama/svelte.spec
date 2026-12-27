<script>
	import { State, play } from './trace.svelte.js';

	export const g = new State();

	/** @type {Record<number, string>} */
	const styles = {
		1: "width: 44px; height: 6px; transform: rotate(3deg)",
		2: "transform: rotate(3deg)",
		3: "position: absolute",
		4: "transform: rotate(3deg)",
		5: "transform: scale(2)",
		6: "position: relative; height: 6px; transform: rotate(3deg)"
	};

	// an effect of the flush, which runs before the animations start
	$effect(() => g.effect());
</script>

<ul>
	{#each g.keys as key (key)}
		<li
			data-key={key}
			style={styles[key]}
			in:play={{ delay: 0, duration: 64 }}
			animate:g.fn={g.par(key)}
			onintrostart={g.event}
			onintroend={g.event}
			onoutrostart={g.event}
			onoutroend={g.event}
		>{key}</li>
	{/each}
</ul>
