<script>
	import { say } from './stores.js';
	let { stores, api } = $props();
	const [a, b] = stores;
	api.read = () => {
		say(() => $a);
		say(() => $b);
	};
	api.write = (v) => {
		$a = v;
	};
	$effect(() => () => {
		say(() => $a);
		$a = 5;
		say(() => $a);
	});
</script>

{say(() => $a)}
