<script>
	import { call } from './stores.js';
	var state = call('first');
	var state = $state('a');
	var derived = $state('b');
	var derived = call('derived');
	let kept = $state('x');
</script>

<p>{kept}</p>
<p>{state}</p>
<p>{$derived('x')}</p>
