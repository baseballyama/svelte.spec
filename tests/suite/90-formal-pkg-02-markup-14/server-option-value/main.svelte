<script>
	let one = $state(1);
	let s = $state('1');
	let a = $state('a > b');
	let x = $state('x  y');
	let y = $state('x y');
</script>

<select value={one}><option>{one}</option><option>1</option><option> 1
	</option><option>
 a > b </option><option> x  y </option><option value={a}>{x}</option></select>
<select value={s}><option>{one}</option><option>1</option><option> 1
	</option><option>
 a > b </option><option> x  y </option><option value={a}>{x}</option></select>
<select value={a}><option>{one}</option><option>1</option><option> 1
	</option><option>
 a > b </option><option> x  y </option><option value={a}>{x}</option></select>
<select value={x}><option>{one}</option><option>1</option><option> 1
	</option><option>
 a > b </option><option> x  y </option><option value={a}>{x}</option></select>
<select value={y}><option>{one}</option><option>1</option><option> 1
	</option><option>
 a > b </option><option> x  y </option><option value={a}>{x}</option></select>
