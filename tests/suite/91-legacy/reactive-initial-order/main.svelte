<script>
	let a = 1;
	$: console.log('first', a);
	console.log('script 1');
	$: console.log('second', a);
	console.log('script 2');
</script>

<p>{(console.log('template'), a)}</p>
