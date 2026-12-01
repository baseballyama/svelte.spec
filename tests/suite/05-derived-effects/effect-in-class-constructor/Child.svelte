<script>
	let { n } = $props();
	class Watcher {
		constructor(get) {
			$effect(() => {
				console.log('watch ' + get());
				return () => console.log('teardown');
			});
		}
	}
	new Watcher(() => n);
</script>
