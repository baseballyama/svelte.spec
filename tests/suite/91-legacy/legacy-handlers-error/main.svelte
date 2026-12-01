<script>
	import { handlers } from 'svelte/legacy';
</script>

<button onclick={handlers(() => { throw Object.assign(new Error('boom'), { code: 'user_error' }); }, () => console.log('second'))}>x</button>
