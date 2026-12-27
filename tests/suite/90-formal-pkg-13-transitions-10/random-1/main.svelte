<script>
	import { State, play } from './trace.svelte.js';

	export const g = new State();

	/** @type {Record<number, string>} */
	const styles = {
		1: "position: relative; width: 44px; transform: rotate(3deg)",
		2: "position: absolute; width: 44px; height: 6px; transform: rotate(3deg)",
		3: "position: relative; width: 44px; height: 6px; transform: rotate(3deg)",
		4: "width: 44px; height: 6px",
		5: "width: 44px; height: 6px; transform: scale(2)",
		6: "height: 6px; transform: rotate(3deg)"
	};

	// an effect of the flush, which runs before the animations start
	$effect(() => g.effect());
</script>

<ul>
	{#each g.keys as key (key)}
		<li
			data-key={key}
			style={styles[key]}
			out:play={{ delay: 0, duration: 128 }}
			animate:g.fn={g.par(key)}
			onintrostart={g.event}
			onintroend={g.event}
			onoutrostart={g.event}
			onoutroend={g.event}
		>{key}</li>
	{/each}
</ul>
