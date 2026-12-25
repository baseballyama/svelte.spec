<script>
	import { text } from './stores.js';
	import * as ns from './exports.js';
	import { word } from './exports.js';
	import { word as renamed } from './exports.js';
	let { prop = text('prop'), other: alias = text('alias') } = $props();
	const c = text('c');
	let l = text('l');
	var v = text('v');
	{
		var nested = text('nested');
	}
	const { o, p: [q] } = { o: text('o'), p: [text('q')] };
	function f() {}
	f.subscribe = text('f').subscribe;
	class K {
		static subscribe = text('K').subscribe;
	}
	const all = [$word, $renamed, $prop, $alias, $c, $l, $v, $nested, $o, $q, $f, $K, typeof $ns].join();
</script>

<p>{all}</p>
<p>{$word}</p>
<p>{$renamed}</p>
<p>{$prop}</p>
<p>{$alias}</p>
<p>{$c}</p>
<p>{$l}</p>
<p>{$v}</p>
<p>{$nested}</p>
<p>{$o}</p>
<p>{$q}</p>
<p>{$f}</p>
<p>{$K}</p>
