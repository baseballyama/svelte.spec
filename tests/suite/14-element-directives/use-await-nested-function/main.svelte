<script>
	const a = () => {};
	const p = Promise.resolve(1);
</script>

<div use:a={async () => await p}></div>
