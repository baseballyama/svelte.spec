<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

<button onclick={() => x++}>x</button>
