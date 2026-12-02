<script>
	let count = $state(0);
</script>

<button
	onclick={async (e) => {
		console.log('before', e.type);
		await Promise.resolve();
		count++;
		console.log('after');
	}}>{count}</button
>
<p
	onping={async function () {
		await Promise.resolve();
		console.log('ping after await', this.nodeName);
	}}
></p>
