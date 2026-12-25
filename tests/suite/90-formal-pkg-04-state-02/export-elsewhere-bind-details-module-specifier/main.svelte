<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

<details bind:open={x}></details>
