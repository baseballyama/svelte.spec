<script>
	import state from './state.js';
	var a = $state(1);
	{
		var b = $state($state);
		for (var c of $state(2)) console.log(c);
	}
	console.log(a, b, state);
</script>
