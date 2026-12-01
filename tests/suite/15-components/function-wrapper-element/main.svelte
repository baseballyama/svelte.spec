<script>
	import Wrapper from './wrapper.js';
	let name = $state('world');
</script>

<button onclick={() => (name = 'you')}>change</button>
<Wrapper {name} />
