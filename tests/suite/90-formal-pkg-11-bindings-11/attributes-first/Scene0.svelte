<script>
	import { acts } from './state.js';
	let v = $state(3);
	let s = $state({ type: 'number', value: 5, title: 'a' });
	acts.vars = () => ({ v });
	acts.title = () => (s.title = 'b');
	acts.value = () => (s.value = 6);
	acts.both = () => {
		s.value = 8;
		v = 9;
	};
</script>

<input data-el {...s} bind:value={v} />
