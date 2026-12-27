<script module>
	import { effect } from './stores.js';
	let count = $state(1);
	let seen = $state('');
	function track() {
		$effect(() => {
			seen = `seen ${count}`;
		});
	}
	export { effect };
</script>

<script>
	track();
</script>

<button onclick={() => (count += 10)}>{count}, {seen}</button>
