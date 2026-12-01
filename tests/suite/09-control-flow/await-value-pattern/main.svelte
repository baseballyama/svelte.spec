<script>
	const value = { a: 1, b: [2, 3] };
	const promise = Promise.reject({ code: 'E' });
	promise.catch(() => {});
</script>

<p>{#await value then { a, b: [first, ...rest] }}{a}:{first}:{rest.length}{/await}</p>
<p>{#await promise}...{:catch { code }}{code}{/await}</p>
