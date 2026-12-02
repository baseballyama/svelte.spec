<script>
	import Option from './Option.svelte';
</script>

<select value={await Promise.resolve('dog')}>
	<option>none</option>
	<option>{await Promise.resolve('dog')}</option>
	<option>cat</option>
</select>

<select value={await Promise.resolve('dog')}>
	<Option value="">none</Option>
	<Option value={await Promise.resolve('dog')}>Dog</Option>
	<Option value="cat">Cat</Option>
</select>

<select value={42}>
	<option>{await Promise.resolve(42)}</option>
</select>
