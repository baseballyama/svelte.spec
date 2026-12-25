<script>
	import { writable } from 'svelte/store';

	{
		var state = writable('store');
	}
</script>

<p>{$state}</p>
