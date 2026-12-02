<script>
	const data = $state({ a: 1 });
</script>

<button onclick={() => {
	console.info(data);
	console.debug('x', data);
	console.dir(data);
	console.group(data);
	console.groupEnd();
	console.groupCollapsed([data]);
	console.groupEnd();
}}>log</button>
