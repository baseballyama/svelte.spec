<script module>
	try { console.log(specMissing); } catch (e) { console.log(e.name); }
	try { specMissing = 1; } catch (e) { console.log(e.name); }
	try { specMissing += 1; } catch (e) { console.log(e.name); }
	try { specMissing++; } catch (e) { console.log(e.name); }
	try { specMissing(); } catch (e) { console.log(e.name); }
	console.log(typeof specMissing);
</script>

<script>
	try { console.log(specMissing); } catch (e) { console.log(e.name); }
	try { specMissing = 1; } catch (e) { console.log(e.name); }
	try { specMissing += 1; } catch (e) { console.log(e.name); }
	try { specMissing++; } catch (e) { console.log(e.name); }
	try { specMissing(); } catch (e) { console.log(e.name); }
	console.log(typeof specMissing);
</script>

<p>{(() => {
	try { console.log(specMissing); } catch (e) { console.log(e.name); }
	try { specMissing = 1; } catch (e) { console.log(e.name); }
	try { specMissing += 1; } catch (e) { console.log(e.name); }
	try { specMissing++; } catch (e) { console.log(e.name); }
	try { specMissing(); } catch (e) { console.log(e.name); }
	console.log(typeof specMissing);
	return 'done';
})()} {typeof specMissing}</p>
