<script>
	import { writable } from 'svelte/store';

	const a = writable(1);
	let result = 'none';

	switch ($a) {
		case 1:
			let a = 'one';
			result = a;
	}
</script>

<p>{result}</p>
