<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

{#each [{ n: 1 }] as x}<button onclick={() => x.n++}>{x.n}</button>{/each}<button onclick={(x) => (x = 2)}>x</button>
