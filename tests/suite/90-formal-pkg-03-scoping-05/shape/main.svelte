<script>
	import { say, custom, logged, objects } from './stores.js';
	const a = custom(0, { init: 1, returns: 'nullish' });
	const b = { subscribe: 1 };
	const c = 5;
	const d = 'text';
	const e = null;
	const f = undefined;
	const g = false;
	const h = custom(2, { init: 1, returns: 'null' });
	say(() => $a);
	say(() => $b);
	say(() => $c);
	say(() => $d);
	say(() => $e);
	say(() => $f);
	say(() => $g);
	say(() => $h);
</script>



