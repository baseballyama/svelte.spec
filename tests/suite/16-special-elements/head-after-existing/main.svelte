<script>
	const pre = document.createElement('meta');
	pre.name = 'pre-existing';
	document.head.append(pre);
</script>

<svelte:head>
	<meta name="spec-test" content="a" />
</svelte:head>
