<script>
	let app;
	$effect(() => {
		const doc_listener = (e) => console.log('document', e.currentTarget === document);
		const app_listener = (e) => console.log('app', e.currentTarget === app);
		document.addEventListener('click', doc_listener);
		app.addEventListener('click', app_listener);
		return () => {
			document.removeEventListener('click', doc_listener);
			app.removeEventListener('click', app_listener);
		};
	});
	function onclick(e) {
		console.log('button', e.currentTarget === e.target);
	}
</script>

<div bind:this={app}>
	<button {onclick}><span>x</span></button>
</div>
