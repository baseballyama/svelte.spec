<script>
	import { State, play } from './trace.svelte.js';

	export const g = new State();

	/** @type {Record<number, string>} */
	const styles = {
		1: "width: 44px; transform: scale(2)",
		2: "height: 6px; transform: rotate(3deg)",
		3: "width: 44px; height: 6px",
		4: "position: fixed; height: 6px",
		5: "position: relative; height: 6px; transform: scale(2)",
		6: "height: 6px"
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
			animate:g.fn
			onintrostart={g.event}
			onintroend={g.event}
			onoutrostart={g.event}
			onoutroend={g.event}
		>{key}</li>
	{/each}
</ul>
