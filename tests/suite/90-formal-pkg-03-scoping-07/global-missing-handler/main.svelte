<button onclick={() => {
	try { console.log(specMissing); } catch (e) { console.log(e.name); }
	try { specMissing = 1; } catch (e) { console.log(e.name); }
	try { specMissing += 1; } catch (e) { console.log(e.name); }
	try { specMissing++; } catch (e) { console.log(e.name); }
	try { specMissing(); } catch (e) { console.log(e.name); }
	console.log(typeof specMissing);
}}>log</button>
