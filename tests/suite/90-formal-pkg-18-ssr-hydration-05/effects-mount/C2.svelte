<script>
	import { script, ran, act } from './run.js';
	script('then');
	$effect(() => ran('effect', 'then effect'));
</script>

<i use:act={'i action'}></i>
