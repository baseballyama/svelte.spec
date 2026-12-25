<script module>
	import { text } from './stores.js';
	import standard, { word } from './exports.js';
	export const c = text('c');
	let l = text('l');
	for (var v of [text('v')]);
	const [q] = [text('q')];
	function f() {}
	f.subscribe = text('f').subscribe;
	class K {
		static subscribe = text('K').subscribe;
	}
</script>

<script>
	const all = [$word, $c, $l, $v, $q, $f, $K].join();
</script>

<p>{all}</p>
<p>{$standard('x')}</p>
<p>{$word}</p>
<p>{$c}</p>
<p>{$l}</p>
<p>{$v}</p>
<p>{$q}</p>
<p>{$f}</p>
<p>{$K}</p>
