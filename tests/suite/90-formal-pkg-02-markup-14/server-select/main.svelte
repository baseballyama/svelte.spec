<script>
	let v0 = $state(1);
	let v1 = $state('1');
	let v2 = $state(0);
	let v3 = $state(NaN);
	let v4 = $state(true);
	let v5 = $state(null);
	let v6 = $state(undefined);
	let v7 = $state('');
	let neg = $state(-0);
	let xs = $state([1]);
	let none = $state('zz');
</script>

<select value={v0}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={v1}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={neg}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={v3}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={v4}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={v5}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={v7}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={xs}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
<select value={none}><option value={v0}>o0</option><option value={v1}>o1</option><option value={v2}>o2</option><option value={v3}>o3</option><option value={v4}>o4</option><option value={v5}>o5</option><option value={v6}>o6</option><option value={v7}>o7</option></select>
