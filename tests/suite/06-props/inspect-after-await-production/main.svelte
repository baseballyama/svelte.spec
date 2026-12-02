<script>
	const test = async () => 'test';
	await test();
	$inspect('inspect after await');
	$inspect('with after await').with(console.log);
</script>

<p>works</p>
