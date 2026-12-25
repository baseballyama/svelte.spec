<script>
	let x = 0, y;
	import { count as Foo } from './stores.js';
	const f = () => $Foo;
	$: y = x;
</script>

{$Foo}
